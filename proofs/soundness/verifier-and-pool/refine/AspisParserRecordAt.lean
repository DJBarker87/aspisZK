import AspisParserRowShapes
import AspisParserExpandedValidation

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- A bounded get returns the exact framed interval, with no clipping. -/
theorem range_get (b : Slice U8) (a z : Usize)
    (ha : a.val ≤ z.val) (hz : z.val ≤ b.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := a, «end» := z } = .ok (some (byteSlice b a.val (z.val-a.val))) := by
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, UScalar.le_equiv,ha,hz]
  apply Slice.ext
  simp [byteSlice,List.slice]

/-- Exact bounded framing: the returned slice includes all five header bytes.
The parser result is preserved, including each wire error. Both wrapping
additions are proved ordinary additions on the bounded caller domain. -/
theorem parse_record_at_bounded (bytes : Slice U8) (row : U8)
    (offset : Usize) (hrow : row.val < 27)
    (hsmall : offset.val+5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2 ≤ 65535)
    (hbound : offset.val+5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2 ≤ bytes.val.length) :
    ∃ next : Usize,
      next.val = offset.val+5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2 ∧
      r1_wire.parse_record_at bytes row offset =
        (do let r ← r1_wire.parse_record row
              (byteSlice bytes offset.val (5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2))
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              .ok (.Ok (byteSlice bytes offset.val
                (5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2), next))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                ((Slice U8) × Usize) (core.convert.FromSame r1_wire.Error) residual) := by
  obtain ⟨tag,size,hshape,_,hsize⟩ := row_shape_model row hrow
  let len := Usize.wrapping_add 5#usize size
  let next := Usize.wrapping_add offset len
  have hl : len.val = 5+size.val := usize_wrapping_add_val_small _ _ (by simp; omega)
  have hn : next.val = offset.val+5+size.val := by
    dsimp [next]
    rw [usize_wrapping_add_val_small _ _ (by omega),hl]
    omega
  refine ⟨next,by omega,?_⟩
  have hg := range_get bytes offset next (by omega) (by omega)
  have hd : next.val-offset.val = 5+(AspisR1.OraclePortCompactDraft.rowShape row.val).2 := by omega
  rw [hd] at hg
  simp only [r1_wire.parse_record_at,hshape,bind_ok,core.option.Option.unwrap, Result.ofOption,
    lift]
  change (Aeneas.Std.bind (core.slice.Slice.get
    (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      {start := offset, «end» := next}) _) = _
  rw [hg]
  simp only [bind_ok]
  rfl

#print axioms range_get
#print axioms parse_record_at_bounded
end AspisRefine.Parser
