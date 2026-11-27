import AspisParserRecordBridge
import AspisParserSemanticLoop

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- The emitted sequential record parser, with an explicit accumulator.
The length proof only makes the final fixed array representable. -/
def prefixChain (bytes : Slice U8) (root : Array U8 32#usize) :
    (fuel : Nat) → U8 → Usize → (acc : List (Slice U8)) →
    Result (core.result.Result r1_wire.Prefix r1_wire.Error)
  | 0, _, offset, acc =>
      if offset != Slice.len bytes then .ok (.Err r1_wire.Error.TrailingBytes)
      else if h : acc.length=27 then
        .ok (.Ok {c1_root := root, records := Array.from acc (by simpa using h)})
      else .fail .panic
  | fuel+1, row, offset, acc => do
      let r ← r1_wire.parse_record_at bytes row offset
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue p =>
        let (record,next) := p
        prefixChain bytes root fuel (U8.wrapping_add row 1#u8) next
          (acc++[record])
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          r1_wire.Prefix (core.convert.FromSame r1_wire.Error) residual

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

/-- Exact factorization of the pinned Prefix.parse chain, including its root
conversion, all 27 record calls and final trailing-byte check. -/
theorem prefix_parse_chain_factor (bytes : Slice U8) :
    r1_wire.Prefix.parse bytes =
      (do if Slice.len bytes < 32#usize then .ok (.Err (r1_wire.Error.Length 0#u8))
          else do
            let s ← core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) bytes {«end» := 32#usize}
            let r ← core.array.TryFromSharedArraySlice.try_from 32#usize s
            match r with
            | .Ok root => prefixChain bytes root 27 0#u8 32#usize []
            | .Err _ => .ok (.Err (r1_wire.Error.Length 0#u8))) := by
  have h0 : U8.wrapping_add 0#u8 1#u8 = 1#u8 := by decide
  have h1 : U8.wrapping_add 1#u8 1#u8 = 2#u8 := by decide
  have h2 : U8.wrapping_add 2#u8 1#u8 = 3#u8 := by decide
  have h3 : U8.wrapping_add 3#u8 1#u8 = 4#u8 := by decide
  have h4 : U8.wrapping_add 4#u8 1#u8 = 5#u8 := by decide
  have h5 : U8.wrapping_add 5#u8 1#u8 = 6#u8 := by decide
  have h6 : U8.wrapping_add 6#u8 1#u8 = 7#u8 := by decide
  have h7 : U8.wrapping_add 7#u8 1#u8 = 8#u8 := by decide
  have h8 : U8.wrapping_add 8#u8 1#u8 = 9#u8 := by decide
  have h9 : U8.wrapping_add 9#u8 1#u8 = 10#u8 := by decide
  have h10 : U8.wrapping_add 10#u8 1#u8 = 11#u8 := by decide
  have h11 : U8.wrapping_add 11#u8 1#u8 = 12#u8 := by decide
  have h12 : U8.wrapping_add 12#u8 1#u8 = 13#u8 := by decide
  have h13 : U8.wrapping_add 13#u8 1#u8 = 14#u8 := by decide
  have h14 : U8.wrapping_add 14#u8 1#u8 = 15#u8 := by decide
  have h15 : U8.wrapping_add 15#u8 1#u8 = 16#u8 := by decide
  have h16 : U8.wrapping_add 16#u8 1#u8 = 17#u8 := by decide
  have h17 : U8.wrapping_add 17#u8 1#u8 = 18#u8 := by decide
  have h18 : U8.wrapping_add 18#u8 1#u8 = 19#u8 := by decide
  have h19 : U8.wrapping_add 19#u8 1#u8 = 20#u8 := by decide
  have h20 : U8.wrapping_add 20#u8 1#u8 = 21#u8 := by decide
  have h21 : U8.wrapping_add 21#u8 1#u8 = 22#u8 := by decide
  have h22 : U8.wrapping_add 22#u8 1#u8 = 23#u8 := by decide
  have h23 : U8.wrapping_add 23#u8 1#u8 = 24#u8 := by decide
  have h24 : U8.wrapping_add 24#u8 1#u8 = 25#u8 := by decide
  have h25 : U8.wrapping_add 25#u8 1#u8 = 26#u8 := by decide
  have h26 : U8.wrapping_add 26#u8 1#u8 = 27#u8 := by decide
  simp only [UScalar.ofNat,UScalar.ofNatCore] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26
  simp only [r1_wire.Prefix.parse,UScalar.ofNat,UScalar.ofNatCore]
  split
  · rfl
  · apply congrArg (Aeneas.Std.bind _)
    funext s
    apply congrArg (Aeneas.Std.bind _)
    funext r
    cases r with
    | Err e => rfl
    | Ok root =>
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 0#u8 32#usize) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result0
      apply congrArg (Aeneas.Std.bind _)
      funext cf0
      cases cf0
      case Break residual => rfl
      rename_i pair0
      rcases pair0 with ⟨record0,off0⟩
      change _ = prefixChain bytes root 26 (U8.wrapping_add 0#u8 1#u8) off0 [record0]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h0]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 1#u8 off0) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result1
      apply congrArg (Aeneas.Std.bind _)
      funext cf1
      cases cf1
      case Break residual => rfl
      rename_i pair1
      rcases pair1 with ⟨record1,off1⟩
      change _ = prefixChain bytes root 25 (U8.wrapping_add 1#u8 1#u8) off1 [record0,record1]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h1]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 2#u8 off1) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result2
      apply congrArg (Aeneas.Std.bind _)
      funext cf2
      cases cf2
      case Break residual => rfl
      rename_i pair2
      rcases pair2 with ⟨record2,off2⟩
      change _ = prefixChain bytes root 24 (U8.wrapping_add 2#u8 1#u8) off2 [record0,record1,record2]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h2]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 3#u8 off2) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result3
      apply congrArg (Aeneas.Std.bind _)
      funext cf3
      cases cf3
      case Break residual => rfl
      rename_i pair3
      rcases pair3 with ⟨record3,off3⟩
      change _ = prefixChain bytes root 23 (U8.wrapping_add 3#u8 1#u8) off3 [record0,record1,record2,record3]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h3]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 4#u8 off3) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result4
      apply congrArg (Aeneas.Std.bind _)
      funext cf4
      cases cf4
      case Break residual => rfl
      rename_i pair4
      rcases pair4 with ⟨record4,off4⟩
      change _ = prefixChain bytes root 22 (U8.wrapping_add 4#u8 1#u8) off4 [record0,record1,record2,record3,record4]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h4]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 5#u8 off4) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result5
      apply congrArg (Aeneas.Std.bind _)
      funext cf5
      cases cf5
      case Break residual => rfl
      rename_i pair5
      rcases pair5 with ⟨record5,off5⟩
      change _ = prefixChain bytes root 21 (U8.wrapping_add 5#u8 1#u8) off5 [record0,record1,record2,record3,record4,record5]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h5]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 6#u8 off5) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result6
      apply congrArg (Aeneas.Std.bind _)
      funext cf6
      cases cf6
      case Break residual => rfl
      rename_i pair6
      rcases pair6 with ⟨record6,off6⟩
      change _ = prefixChain bytes root 20 (U8.wrapping_add 6#u8 1#u8) off6 [record0,record1,record2,record3,record4,record5,record6]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h6]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 7#u8 off6) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result7
      apply congrArg (Aeneas.Std.bind _)
      funext cf7
      cases cf7
      case Break residual => rfl
      rename_i pair7
      rcases pair7 with ⟨record7,off7⟩
      change _ = prefixChain bytes root 19 (U8.wrapping_add 7#u8 1#u8) off7 [record0,record1,record2,record3,record4,record5,record6,record7]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h7]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 8#u8 off7) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result8
      apply congrArg (Aeneas.Std.bind _)
      funext cf8
      cases cf8
      case Break residual => rfl
      rename_i pair8
      rcases pair8 with ⟨record8,off8⟩
      change _ = prefixChain bytes root 18 (U8.wrapping_add 8#u8 1#u8) off8 [record0,record1,record2,record3,record4,record5,record6,record7,record8]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h8]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 9#u8 off8) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result9
      apply congrArg (Aeneas.Std.bind _)
      funext cf9
      cases cf9
      case Break residual => rfl
      rename_i pair9
      rcases pair9 with ⟨record9,off9⟩
      change _ = prefixChain bytes root 17 (U8.wrapping_add 9#u8 1#u8) off9 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h9]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 10#u8 off9) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result10
      apply congrArg (Aeneas.Std.bind _)
      funext cf10
      cases cf10
      case Break residual => rfl
      rename_i pair10
      rcases pair10 with ⟨record10,off10⟩
      change _ = prefixChain bytes root 16 (U8.wrapping_add 10#u8 1#u8) off10 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h10]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 11#u8 off10) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result11
      apply congrArg (Aeneas.Std.bind _)
      funext cf11
      cases cf11
      case Break residual => rfl
      rename_i pair11
      rcases pair11 with ⟨record11,off11⟩
      change _ = prefixChain bytes root 15 (U8.wrapping_add 11#u8 1#u8) off11 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h11]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 12#u8 off11) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result12
      apply congrArg (Aeneas.Std.bind _)
      funext cf12
      cases cf12
      case Break residual => rfl
      rename_i pair12
      rcases pair12 with ⟨record12,off12⟩
      change _ = prefixChain bytes root 14 (U8.wrapping_add 12#u8 1#u8) off12 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h12]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 13#u8 off12) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result13
      apply congrArg (Aeneas.Std.bind _)
      funext cf13
      cases cf13
      case Break residual => rfl
      rename_i pair13
      rcases pair13 with ⟨record13,off13⟩
      change _ = prefixChain bytes root 13 (U8.wrapping_add 13#u8 1#u8) off13 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h13]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 14#u8 off13) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result14
      apply congrArg (Aeneas.Std.bind _)
      funext cf14
      cases cf14
      case Break residual => rfl
      rename_i pair14
      rcases pair14 with ⟨record14,off14⟩
      change _ = prefixChain bytes root 12 (U8.wrapping_add 14#u8 1#u8) off14 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h14]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 15#u8 off14) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result15
      apply congrArg (Aeneas.Std.bind _)
      funext cf15
      cases cf15
      case Break residual => rfl
      rename_i pair15
      rcases pair15 with ⟨record15,off15⟩
      change _ = prefixChain bytes root 11 (U8.wrapping_add 15#u8 1#u8) off15 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h15]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 16#u8 off15) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result16
      apply congrArg (Aeneas.Std.bind _)
      funext cf16
      cases cf16
      case Break residual => rfl
      rename_i pair16
      rcases pair16 with ⟨record16,off16⟩
      change _ = prefixChain bytes root 10 (U8.wrapping_add 16#u8 1#u8) off16 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h16]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 17#u8 off16) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result17
      apply congrArg (Aeneas.Std.bind _)
      funext cf17
      cases cf17
      case Break residual => rfl
      rename_i pair17
      rcases pair17 with ⟨record17,off17⟩
      change _ = prefixChain bytes root 9 (U8.wrapping_add 17#u8 1#u8) off17 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h17]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 18#u8 off17) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result18
      apply congrArg (Aeneas.Std.bind _)
      funext cf18
      cases cf18
      case Break residual => rfl
      rename_i pair18
      rcases pair18 with ⟨record18,off18⟩
      change _ = prefixChain bytes root 8 (U8.wrapping_add 18#u8 1#u8) off18 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h18]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 19#u8 off18) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result19
      apply congrArg (Aeneas.Std.bind _)
      funext cf19
      cases cf19
      case Break residual => rfl
      rename_i pair19
      rcases pair19 with ⟨record19,off19⟩
      change _ = prefixChain bytes root 7 (U8.wrapping_add 19#u8 1#u8) off19 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h19]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 20#u8 off19) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result20
      apply congrArg (Aeneas.Std.bind _)
      funext cf20
      cases cf20
      case Break residual => rfl
      rename_i pair20
      rcases pair20 with ⟨record20,off20⟩
      change _ = prefixChain bytes root 6 (U8.wrapping_add 20#u8 1#u8) off20 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h20]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 21#u8 off20) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result21
      apply congrArg (Aeneas.Std.bind _)
      funext cf21
      cases cf21
      case Break residual => rfl
      rename_i pair21
      rcases pair21 with ⟨record21,off21⟩
      change _ = prefixChain bytes root 5 (U8.wrapping_add 21#u8 1#u8) off21 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h21]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 22#u8 off21) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result22
      apply congrArg (Aeneas.Std.bind _)
      funext cf22
      cases cf22
      case Break residual => rfl
      rename_i pair22
      rcases pair22 with ⟨record22,off22⟩
      change _ = prefixChain bytes root 4 (U8.wrapping_add 22#u8 1#u8) off22 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h22]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 23#u8 off22) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result23
      apply congrArg (Aeneas.Std.bind _)
      funext cf23
      cases cf23
      case Break residual => rfl
      rename_i pair23
      rcases pair23 with ⟨record23,off23⟩
      change _ = prefixChain bytes root 3 (U8.wrapping_add 23#u8 1#u8) off23 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h23]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 24#u8 off23) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result24
      apply congrArg (Aeneas.Std.bind _)
      funext cf24
      cases cf24
      case Break residual => rfl
      rename_i pair24
      rcases pair24 with ⟨record24,off24⟩
      change _ = prefixChain bytes root 2 (U8.wrapping_add 24#u8 1#u8) off24 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23,record24]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h24]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 25#u8 off24) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result25
      apply congrArg (Aeneas.Std.bind _)
      funext cf25
      cases cf25
      case Break residual => rfl
      rename_i pair25
      rcases pair25 with ⟨record25,off25⟩
      change _ = prefixChain bytes root 1 (U8.wrapping_add 25#u8 1#u8) off25 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23,record24,record25]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h25]
      change (Aeneas.Std.bind (r1_wire.parse_record_at bytes 26#u8 off25) _) = _
      apply congrArg (Aeneas.Std.bind _)
      funext result26
      apply congrArg (Aeneas.Std.bind _)
      funext cf26
      cases cf26
      case Break residual => rfl
      rename_i pair26
      rcases pair26 with ⟨record26,off26⟩
      change _ = prefixChain bytes root 0 (U8.wrapping_add 26#u8 1#u8) off26 [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23,record24,record25,record26]
      simp only [UScalar.ofNat,UScalar.ofNatCore,h26]
      change (if off26 != Slice.len bytes then Result.ok (core.result.Result.Err r1_wire.Error.TrailingBytes) else Result.ok (core.result.Result.Ok ({c1_root := root,records := Array.make 27#usize [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23,record24,record25,record26]} : r1_wire.Prefix))) = (if off26 != Slice.len bytes then Result.ok (core.result.Result.Err r1_wire.Error.TrailingBytes) else Result.ok (core.result.Result.Ok ({c1_root := root,records := Array.make 27#usize [record0,record1,record2,record3,record4,record5,record6,record7,record8,record9,record10,record11,record12,record13,record14,record15,record16,record17,record18,record19,record20,record21,record22,record23,record24,record25,record26]} : r1_wire.Prefix)))
      rfl

#print axioms prefix_parse_chain_factor
end AspisRefine.Parser
